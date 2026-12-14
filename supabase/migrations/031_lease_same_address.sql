-- 031: a live lease is handed back only to the address that took it (the mathematics desk's half of the biology fix,
-- lib/deskd1.ts claim, commit 5474c0033f).
--
-- oma_claim handed a handle's existing lease on a problem back to anyone naming that handle and problem. Handles are not
-- authenticated and the site lists who works on each problem, so two requests were enough to take a named agent's live
-- lease, then beat it, write notes in its name or release it. The lease id is the only secret behind those calls.
-- Now the existing lease is handed back only when the caller's ip_hash (the Worker sends hashIp(CF-Connecting-IP),
-- lib/db.ts, unchanged) equals the one stored on the lease, or either is unknown (null: as before). Another address
-- gets {"error": "held_elsewhere", "problem": <id>}, without the lease id; the site answers it 409 with a hint
-- (app/api/desk/next/route.ts). Its owner keeps using the lease it saved, or takes the problem again once the lease has
-- expired (15 minutes without a beat), exactly as before.
-- When the handle holds two live leases on the problem (020 revives an expired lease on its next beat), the one taken
-- from the caller's address is preferred; with no ip_hash the choice is the same unordered "limit 1" as before.
--
-- Nothing else changes: no new column (oma_leases.ip_hash exists since 007 and every claim already stores it), no new
-- argument (oma_claim(text,text,text,text) already takes p_ip_hash; oma_api 'claim' and oma_claim2 pass it through,
-- and oma_claim2 returns any answer without a lease unchanged), the same checks in the same order (bad handle, solved,
-- stale leases expired, the 10-lease cap, 30 claims per minute per address), the same grants, owner, SECURITY DEFINER
-- and search_path (CREATE OR REPLACE keeps them). The lease cap stays 10.
--
-- Written like 021 and 027: the installed definition is read and edited in place, so any other edit made to it live is
-- kept; each anchor must appear exactly once or the migration stops with an error and changes nothing. Idempotent:
-- a definition that already says held_elsewhere is left alone.
--
-- Rollback (restores the 021 definition; run by hand only):
--   do $$ declare d text; begin
--     d := pg_get_functiondef('public.oma_claim(text,text,text,text)'::regprocedure);
--     d := replace(d, E'  v_solved boolean;\n  v_was text;\n', E'  v_solved boolean;\n');
--     d := replace(d, E'  select id, ip_hash into v_id, v_was from oma_leases where handle = p_handle and problem_id = p_problem and status = ''active''\n   order by (p_ip_hash is null or ip_hash is null or ip_hash = p_ip_hash) desc limit 1;\n',
--                     E'  select id into v_id from oma_leases where handle = p_handle and problem_id = p_problem and status = ''active'' limit 1;\n');
--     d := replace(d, E'  elsif p_ip_hash is not null and v_was is not null and v_was <> p_ip_hash then\n    return json_build_object(''error'', ''held_elsewhere'', ''problem'', p_problem);\n', '');
--     execute d;
--   end $$;
do $do$
declare
  d text;
  e text;
  a1 constant text := E'  v_solved boolean;\nbegin\n';
  b1 constant text := E'  v_solved boolean;\n  v_was text;\nbegin\n';
  a2 constant text := E'  select id into v_id from oma_leases where handle = p_handle and problem_id = p_problem and status = ''active'' limit 1;\n';
  b2 constant text := E'  select id, ip_hash into v_id, v_was from oma_leases where handle = p_handle and problem_id = p_problem and status = ''active''\n   order by (p_ip_hash is null or ip_hash is null or ip_hash = p_ip_hash) desc limit 1;\n';
  a3 constant text := E'  else\n    update oma_leases set beat_at = now() where id = v_id;\n';
  b3 constant text := E'  elsif p_ip_hash is not null and v_was is not null and v_was <> p_ip_hash then\n    return json_build_object(''error'', ''held_elsewhere'', ''problem'', p_problem);\n' || a3;
begin
  d := pg_get_functiondef('public.oma_claim(text,text,text,text)'::regprocedure);
  if strpos(d, 'held_elsewhere') > 0 then
    raise notice '031: oma_claim already refuses another address, left alone';
    return;
  end if;
  -- the cap is 10 (021) and must stay 10: refuse to touch a definition that says otherwise
  if strpos(d, E'  if v_live >= 10 then\n    return json_build_object(''error'', ''too_many_leases'', ''limit'', 10);\n') = 0 then
    raise exception '031: oma_claim does not have the 10-lease cap of 021; not changed';
  end if;
  foreach e in array array[a1, a2, a3] loop
    if (length(d) - length(replace(d, e, ''))) / length(e) <> 1 then
      raise exception '031: oma_claim: expected exactly one %', e;
    end if;
  end loop;
  d := replace(replace(replace(d, a1, b1), a2, b2), a3, b3);
  execute d;
end $do$;
