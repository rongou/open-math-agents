-- Statistics refresh every 15 seconds. Seek the next distinct non-null handle instead of
-- walking every lease. Keep the existing function, ownership, permissions and search path.
-- Before applying, compare both counts on one snapshot and check the index-only plan.
set local lock_timeout = '1s';
do $migration$
declare
  current_def text := pg_get_functiondef('public.oma_stats_raw()'::regprocedure);
  old_expr text := '(select count(distinct handle) from oma_leases)';
  new_expr text := $sql$(with recursive names(h) as (
      select min(handle) from public.oma_leases
      union all
      select (select min(handle) from public.oma_leases where handle > names.h)
      from names where h is not null
    ) select count(h) from names)$sql$;
begin
  if position(old_expr in current_def) = 0 or not exists (
    select 1 from pg_index where indexrelid = 'public.oma_leases_handle_all'::regclass
      and indisvalid and indisready and indpred is null
  ) then raise exception 'Unexpected statistics function or missing handle index'; end if;
  execute replace(current_def,old_expr,new_expr);
end $migration$;

-- The Worker reads solved_compact. Keep the legacy function and its on-demand cache.
-- Pause only its redundant scheduled full copy (the outer LIMIT never limited the JSON).
select cron.alter_job(job_id := jobid, active := false)
from cron.job where jobname = 'oma-snap-solved2000' and active
  and command like '%oma_private.refresh_key(''solved:2000'')%';

-- Rollback: exchange old_expr and new_expr in replace(), use new_expr in the position() guard,
-- then reactivate this single cron job using active := true and the same jobname.
