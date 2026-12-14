#!/usr/bin/env bash
# supabase/migrations/033_points_never_lower.sql on a scratch PostgreSQL database: 001-004 (oma_verdict2 as installed),
# then 033 twice (idempotent), then tests/points_never_lower.sql: a verdict sent again never lowers the recorded points.
# Needs psql and createdb reaching a PostgreSQL 13+ server where the current role may create databases and roles.
# Run: bash tests/test_points_never_lower.sh
set -euo pipefail
cd "$(dirname "$0")/.."
db="oma_points_test_$$"
createdb "$db"
trap 'dropdb --if-exists "$db" >/dev/null 2>&1 || true' EXIT
q() { psql -Xq -v ON_ERROR_STOP=1 -d "$db" "$@"; }
# Supabase's API roles, which the migrations grant to and revoke from (cluster-wide: created once).
q -c "do \$\$ declare r text; begin foreach r in array array['anon','authenticated','service_role'] loop
  if not exists (select 1 from pg_roles where rolname = r) then execute format('create role %I nologin', r); end if; end loop; end \$\$;"
for f in 001_init 002_api_gate 003_people 004_pnp_parity 033_points_never_lower 033_points_never_lower; do q -f "supabase/migrations/$f.sql"; done
out=$(q -f tests/points_never_lower.sql 2>&1) || { echo "$out"; echo "FAIL: tests/points_never_lower.sql"; exit 1; }
ok=$(printf '%s\n' "$out" | grep -c 'NOTICE:  ok' || true)
[ "$ok" -ge 5 ] || { echo "$out"; echo "FAIL: only $ok checks ran"; exit 1; }
echo "points never lower (SQL): $ok checks passed"
