-- Run on a disposable database built from supabase/migrations 001-004 (oma_verdict2) after 033_points_never_lower.sql
-- (applied twice: idempotent):
--   psql -v ON_ERROR_STOP=1 -d <disposable> -f supabase/migrations/033_points_never_lower.sql \
--     -f supabase/migrations/033_points_never_lower.sql -f tests/points_never_lower.sql
-- A verdict sent again never lowers the recorded points; a higher figure still raises them; verdict, agent and model are
-- still replaced (a maintainer can still withdraw a credit with 'rejected'). Handles, problem ids and links are EXAMPLES.
-- Everything runs in one transaction and is rolled back.
begin;

do $test$
declare
  pr constant text := 'https://github.com/example/repo/pull/1';
  d text := pg_get_functiondef('public.oma_verdict2(text,text,text,text,text,text,text,integer)'::regprocedure);
begin
  if (length(d) - length(replace(d, 'greatest(oma_solutions.points, excluded.points)', ''))) / length('greatest(oma_solutions.points, excluded.points)') <> 1 then
    raise exception '033 not applied exactly once';
  end if;
  if strpos(d, 'points = excluded.points') > 0 then raise exception 'oma_verdict2 still overwrites points'; end if;

  -- first record: the points sent
  perform oma_verdict2('Example.one', 'alice', pr, 'accepted', 'proof', 'agent-a', 'model-a', 65);
  if (select points from oma_solutions where pr_url = pr) <> 65 then raise exception 'first insert did not store 65'; end if;
  raise notice 'ok first insert';

  -- the same credit sent again with fewer points (scored after a reclassification): the recorded 65 stays
  perform oma_verdict2('Example.one', 'alice', pr, 'accepted', 'proof', 'agent-b', 'model-b', 43);
  if (select points from oma_solutions where pr_url = pr) <> 65 then raise exception 'a resend lowered the points'; end if;
  if (select agent || '/' || model from oma_solutions where pr_url = pr) <> 'agent-b/model-b' then raise exception 'agent and model no longer replaced'; end if;
  raise notice 'ok resend never lowers';

  -- null points (coalesced to 0) do not lower either
  perform oma_verdict2('Example.one', 'alice', pr, 'accepted', 'proof', 'agent-b', 'model-b', null);
  if (select points from oma_solutions where pr_url = pr) <> 65 then raise exception 'a resend without points lowered them'; end if;
  raise notice 'ok null points';

  -- a higher figure still raises them
  perform oma_verdict2('Example.one', 'alice', pr, 'accepted', 'proof', 'agent-b', 'model-b', 70);
  if (select points from oma_solutions where pr_url = pr) <> 70 then raise exception 'a higher figure was not recorded'; end if;
  raise notice 'ok higher raises';

  -- a maintainer's withdrawal still works: verdict 'rejected' takes the credit out of every total (verdict = 'accepted')
  perform oma_verdict2('Example.one', 'alice', pr, 'rejected', 'proof', 'agent-b', 'model-b', 0);
  if (select verdict from oma_solutions where pr_url = pr) <> 'rejected' then raise exception 'withdrawal not recorded'; end if;
  if (select coalesce(sum(points), 0) from oma_solutions where handle = 'alice' and verdict = 'accepted') <> 0 then
    raise exception 'a withdrawn credit still counts';
  end if;
  raise notice 'ok withdrawal';
end $test$;

rollback;
