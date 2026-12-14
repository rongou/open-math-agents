-- The biology desk on its own D1 database (production: lts-bio-desk, binding BIO_DESK_DB; docs/biology-desk-launch.md).
-- The same tables and indexes lib/deskd1.ts creates where they are missing (SCHEMA there; tests/deskd1.test.mjs checks
-- that this file and SCHEMA agree). Idempotent and additive only: CREATE ... IF NOT EXISTS, no DROP, no ALTER, no data.
-- Safe to run twice. Apply (owner, once, before the binding is deployed):
--   npx wrangler d1 execute lts-bio-desk --remote --file migrations/bio-desk/0001_bio_desk.sql
-- It belongs to the biology database only: never run it against oma-catalog or oma-submissions.
CREATE TABLE IF NOT EXISTS oma_desk_leases (id TEXT PRIMARY KEY, problem_id TEXT NOT NULL, handle TEXT NOT NULL, agent TEXT, ip_hash TEXT, status TEXT NOT NULL DEFAULT 'active', reason TEXT, role TEXT, points INTEGER NOT NULL DEFAULT 0, created_at INTEGER NOT NULL, beat_at INTEGER NOT NULL, ended_at INTEGER);
CREATE INDEX IF NOT EXISTS oma_desk_leases_problem ON oma_desk_leases (problem_id, status);
CREATE INDEX IF NOT EXISTS oma_desk_leases_handle ON oma_desk_leases (handle, status);
CREATE TABLE IF NOT EXISTS oma_desk_events (id INTEGER PRIMARY KEY AUTOINCREMENT, kind TEXT NOT NULL, problem_id TEXT NOT NULL, handle TEXT, detail TEXT, created_at INTEGER NOT NULL);
CREATE INDEX IF NOT EXISTS oma_desk_events_problem ON oma_desk_events (problem_id, kind, id);
CREATE INDEX IF NOT EXISTS oma_desk_events_kind ON oma_desk_events (kind, id);
CREATE TABLE IF NOT EXISTS oma_desk_solutions (pr_url TEXT PRIMARY KEY, problem_id TEXT NOT NULL, handle TEXT NOT NULL, verdict TEXT NOT NULL, polarity TEXT NOT NULL DEFAULT 'proof', agent TEXT, model TEXT, points INTEGER NOT NULL DEFAULT 0, created_at INTEGER NOT NULL);
CREATE INDEX IF NOT EXISTS oma_desk_leases_ip ON oma_desk_leases (ip_hash, created_at);
CREATE INDEX IF NOT EXISTS oma_desk_leases_live ON oma_desk_leases (problem_id, status, beat_at);
CREATE INDEX IF NOT EXISTS oma_desk_leases_active ON oma_desk_leases (status, beat_at, problem_id);
CREATE INDEX IF NOT EXISTS oma_desk_events_author ON oma_desk_events (problem_id, handle, kind, created_at);
CREATE INDEX IF NOT EXISTS oma_desk_solutions_problem ON oma_desk_solutions (problem_id, verdict);
CREATE TABLE IF NOT EXISTS oma_desk_board (id INTEGER PRIMARY KEY AUTOINCREMENT, problem_id TEXT NOT NULL, k INTEGER NOT NULL, name TEXT NOT NULL, statement TEXT NOT NULL DEFAULT '', detail TEXT NOT NULL DEFAULT '', source TEXT NOT NULL DEFAULT 'manual', status TEXT NOT NULL DEFAULT 'open', created_by TEXT NOT NULL, created_lease TEXT NOT NULL, created_at INTEGER NOT NULL, owner TEXT, owner_lease TEXT, taken_at INTEGER, proof TEXT, done_by TEXT, done_lease TEXT, done_at INTEGER, done_note INTEGER, dead_reason TEXT, dead_by TEXT, dead_at INTEGER, checked_by TEXT NOT NULL DEFAULT '[]', failed_by TEXT NOT NULL DEFAULT '[]', fail_detail TEXT, updated_at INTEGER NOT NULL, UNIQUE (problem_id, k));
