-- 032: a lease taken more than 24 hours ago can no longer be revived, renewed or used (owner's decision, 12 Dec 2026).
--
-- Why: tools/oma.sh wrote "Lease: <id>" into every pull request body, so about 1,200 lease ids are public. Since 020,
-- oma_beat revives an expired lease with no time limit, and the lease id is the only secret behind beat, note and
-- release: anyone could take a published lease, bring it back to life and post notes or releases in its owner's name.
--
-- What changes (three functions of the mathematics desk on Supabase, edited in place; nothing else):
--   oma_beat     after the existing "solved -> settled" answer, a lease created more than 24 hours ago is refused:
--                {"stop": true, "status": "lease_too_old", "hint": ...}. An active one is first marked expired
--                (status 'expired', ended_at now(), exactly what oma_claim does to a stale lease), so it stops counting
--                as live and the next claim of that handle on that problem creates a new lease instead of handing the
--                old one back. An expired one is no longer revived. /api/desk/beat answers any stop with HTTP 410;
--                tools/oma.sh beat prints "STOP: lease_too_old. <hint>", deletes the local lease file and exits 3
--                (older copies of oma.sh print "STOP: lease_too_old - drop <id> and take the next problem").
--                tools/oma.sh submit is not blocked: its beat only stops on "settled"; it sends the pull request anyway.
--                oma_beat2 calls oma_beat and returns any answer without "ok" unchanged, so it needs no change.
--   oma_note     the same lookup, plus: created within 24 hours, or still active with a heartbeat in the last 15 minutes
--                (its normal TTL). Otherwise the existing {"error": "unknown_or_old_lease"} (HTTP 409).
--   oma_release  the same update, plus: created within 24 hours, or a heartbeat in the last 15 minutes. Otherwise the
--                existing {"error": "not_active"} (HTTP 409; tools/oma.sh ignores it after a submission).
--   oma_attempt_telemetry_record (029) is not installed on production today; if it is, it gets the same rule as
--                oma_note (answer {"error": "unknown_lease"}). If 029 is applied after this file, run this file again.
--
-- Not changed: oma_claim / oma_claim2 and the 10-lease cap, the 30 claims per minute per address, the 15-minute expiry,
-- the 2-hour window for notes after a lease ends, the 12-notes limit, grants, owners, SECURITY DEFINER and search_path
-- (CREATE OR REPLACE from pg_get_functiondef keeps them). Leases themselves are not touched by this migration.
--
-- Written like 021 and 031: the installed definition is read and edited in place; each anchor must appear exactly once
-- or the migration stops with an error and changes nothing. Idempotent: a definition that already has the 24-hour rule
-- is left alone.
--
-- Rollback: rollback_032.sql (the exact definitions installed before this file, byte for byte).
do $do$
declare
  d text;
  e text;
  -- oma_beat
  a1 constant text := E'    return json_build_object(''stop'', true, ''status'', ''settled'');\n  end if;\n  if v_row.status = ''expired'' then\n';
  b1 constant text := E'    return json_build_object(''stop'', true, ''status'', ''settled'');\n  end if;\n'
    || E'  if v_row.created_at < now() - interval ''24 hours'' then\n'
    || E'    if v_row.status = ''active'' then\n'
    || E'      update oma_leases set status = ''expired'', ended_at = now() where id = p_lease;\n'
    || E'    end if;\n'
    || E'    return json_build_object(''stop'', true, ''status'', ''lease_too_old'',\n'
    || E'      ''hint'', ''This lease is more than 24 hours old and can no longer be renewed. To keep working on '' || v_row.problem_id\n'
    || E'        || '', take a new lease: tools/oma.sh next --problem '' || v_row.problem_id || '' (your files stay as they are). Otherwise take the next problem.'');\n'
    || E'  end if;\n  if v_row.status = ''expired'' then\n';
  -- oma_note
  a2 constant text := E'  select * into v_row from oma_leases where id = p_lease and (status = ''active'' or ended_at > now() - interval ''2 hours'');\n';
  b2 constant text := E'  select * into v_row from oma_leases where id = p_lease and (status = ''active'' or ended_at > now() - interval ''2 hours'')\n'
    || E'    and (created_at > now() - interval ''24 hours'' or (status = ''active'' and beat_at > now() - interval ''15 minutes''));\n';
  -- oma_release
  a3 constant text := E'   where id = p_lease and status = ''active''\n  returning * into v_row;\n';
  b3 constant text := E'   where id = p_lease and status = ''active''\n'
    || E'     and (created_at > now() - interval ''24 hours'' or beat_at > now() - interval ''15 minutes'')\n'
    || E'  returning * into v_row;\n';
  -- oma_attempt_telemetry_record (029, when installed)
  a4 constant text := E'  select * into v from oma_leases where id = p_lease;\n  if not found then return json_build_object(''error'', ''unknown_lease''); end if;\n';
  b4 constant text := E'  select * into v from oma_leases where id = p_lease\n'
    || E'    and (created_at > now() - interval ''24 hours'' or (status = ''active'' and beat_at > now() - interval ''15 minutes''));\n'
    || E'  if not found then return json_build_object(''error'', ''unknown_lease''); end if;\n';
begin
  -- the cap is 10 (021) and must stay 10: this file does not touch oma_claim, and refuses to run if it is not 10
  d := pg_get_functiondef('public.oma_claim(text,text,text,text)'::regprocedure);
  if strpos(d, E'  if v_live >= 10 then\n    return json_build_object(''error'', ''too_many_leases'', ''limit'', 10);\n') = 0 then
    raise exception '032: oma_claim does not have the 10-lease cap of 021; nothing changed';
  end if;

  d := pg_get_functiondef('public.oma_beat(uuid)'::regprocedure);
  if strpos(d, 'lease_too_old') > 0 then
    raise notice '032: oma_beat already refuses old leases, left alone';
  else
    if (length(d) - length(replace(d, a1, ''))) / length(a1) <> 1 then raise exception '032: oma_beat: expected exactly one %', a1; end if;
    execute replace(d, a1, b1);
  end if;

  d := pg_get_functiondef('public.oma_note(uuid,text)'::regprocedure);
  if strpos(d, E'interval ''24 hours''') > 0 then
    raise notice '032: oma_note already refuses old leases, left alone';
  else
    if (length(d) - length(replace(d, a2, ''))) / length(a2) <> 1 then raise exception '032: oma_note: expected exactly one %', a2; end if;
    execute replace(d, a2, b2);
  end if;

  d := pg_get_functiondef('public.oma_release(uuid,text)'::regprocedure);
  if strpos(d, E'interval ''24 hours''') > 0 then
    raise notice '032: oma_release already refuses old leases, left alone';
  else
    if (length(d) - length(replace(d, a3, ''))) / length(a3) <> 1 then raise exception '032: oma_release: expected exactly one %', a3; end if;
    execute replace(d, a3, b3);
  end if;

  if to_regprocedure('public.oma_attempt_telemetry_record(uuid,integer,bigint,bigint,text,text,boolean,text)') is null then
    raise notice '032: oma_attempt_telemetry_record (029) not installed; run 032 again after 029';
  else
    d := pg_get_functiondef('public.oma_attempt_telemetry_record(uuid,integer,bigint,bigint,text,text,boolean,text)'::regprocedure);
    if strpos(d, E'interval ''24 hours''') > 0 then
      raise notice '032: oma_attempt_telemetry_record already refuses old leases, left alone';
    else
      if (length(d) - length(replace(d, a4, ''))) / length(a4) <> 1 then raise exception '032: oma_attempt_telemetry_record: expected exactly one %', a4; end if;
      execute replace(d, a4, b4);
    end if;
  end if;
end $do$;
