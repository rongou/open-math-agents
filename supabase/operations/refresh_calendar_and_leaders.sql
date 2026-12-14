-- Production only. Requires the existing snap_background_refresh and snap_background_cron setup.
-- Run once. Both jobs use the existing single-flight lock and the same SQL as the desk.
-- No scores, events or submission records are written. Keep refreshes bounded even on a busy database.
do $$
begin
  if exists (select 1 from cron.job where jobname in ('oma-snap-cal120','oma-snap-lball'))
     or exists (select 1 from oma_private.snap_bg where key in ('cal:120','lb2:*')) then
    raise exception 'Snapshot already managed. Check its schedule before changing it.';
  end if;
  insert into oma_private.snap_bg (key,sql,"every") values
    ('cal:120','select public.oma_calendar_raw(120)',interval '5 minutes'),
    ('lb2:*','select public.oma_leaderboard2_raw(null::integer)',interval '2 minutes');
  perform cron.schedule('oma-snap-cal120','2-59/5 * * * *',
    $job$set statement_timeout = '30s'; select oma_private.refresh_key('cal:120')$job$);
  perform cron.schedule('oma-snap-lball','1-59/2 * * * *',
    $job$set statement_timeout = '20s'; select oma_private.refresh_key('lb2:*')$job$);
end $$;
-- Roll back only this change in one transaction:
-- select cron.unschedule('oma-snap-cal120'), cron.unschedule('oma-snap-lball');
-- delete from oma_private.snap_bg where key in ('cal:120','lb2:*');
