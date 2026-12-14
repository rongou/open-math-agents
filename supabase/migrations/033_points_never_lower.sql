-- 033: a verdict sent again never lowers the points of a credit already recorded (owner's rule: a credit once shown or
-- paid never reads lower, even for minutes).
--
-- Why: oma_verdict2 upserts the credit by pull request link with "points = excluded.points", so the same credit sent
-- again (a retry of the merger, tools/credit_retries.py, tools/credit_backfill.py, a maintainer replay) overwrote the
-- recorded points with whatever the site computed at that moment. After a reclassification (a problem relabelled a
-- known result or claimed: lib/points.ts `was`) a resend scored later could store fewer points than the credit showed.
--
-- What changes (one function, edited in place; nothing else): oma_verdict2 keeps the higher of the recorded and the
-- sent points on a conflict: "points = greatest(oma_solutions.points, excluded.points)". A first insert is unchanged.
-- verdict, agent and model are still replaced as before, so a maintainer can still withdraw a credit by sending
-- verdict 'rejected' (every total counts verdict = 'accepted' only). What a resend can no longer do is LOWER the
-- points of a credit; that needs a direct SQL update by the owner.
-- The same rule holds on the D1 desk (lib/deskd1.ts: MAX(points, excluded.points)).
--
-- Not changed: oma_verdict (no points), oma_register_reduction (steps: "on conflict (id) do nothing", already never
-- lowered), the closing credit of a reduction ("on conflict (pr_url) do nothing"), grants, owner, SECURITY DEFINER and
-- search_path (CREATE OR REPLACE from pg_get_functiondef keeps them). No row is touched.
--
-- Written like 021, 031 and 032: the installed definition is read and edited in place; the anchor must appear exactly
-- once or the migration stops with an error and changes nothing. Idempotent: a definition that already keeps the
-- higher points is left alone. supabase/pending-review/027_step_refutations.sql (not applied) redefines oma_verdict2
-- with "points = excluded.points" again: if it is applied after this file, run this file again (the anchor is in it too).
--
-- Rollback: rollback_033.sql (the exact definition installed before this file, as pg_get_functiondef gave it on
-- 12 Dec 2026), kept with the patch, not in the repository.
do $do$
declare
  d text;
  a1 constant text := 'model = excluded.model, points = excluded.points';
  b1 constant text := 'model = excluded.model, points = greatest(oma_solutions.points, excluded.points)';
begin
  d := pg_get_functiondef('public.oma_verdict2(text,text,text,text,text,text,text,integer)'::regprocedure);
  if strpos(d, 'greatest(oma_solutions.points, excluded.points)') > 0 then
    raise notice '033: oma_verdict2 already keeps the higher points, left alone';
  else
    if (length(d) - length(replace(d, a1, ''))) / length(a1) <> 1 then raise exception '033: oma_verdict2: expected exactly one %', a1; end if;
    execute replace(d, a1, b1);
  end if;
end $do$;
