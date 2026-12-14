-- Problems proposed through the site's form (/submit), in their own D1 database (binding PROPOSALS_DB, docs/problem-proposals.md).
-- lib/proposals.ts runs the same statements on first use, so applying this file by hand is optional.
-- No address is stored: ip_hash is a salted hash, used only for the per-address daily limit.
CREATE TABLE IF NOT EXISTS proposal (
  n          INTEGER PRIMARY KEY AUTOINCREMENT,
  ref        TEXT NOT NULL UNIQUE,                      -- public reference, P-0001
  key        TEXT NOT NULL,                             -- the status link's secret part (24 hex)
  domain     TEXT NOT NULL CHECK (domain IN ('math', 'physics', 'biology')),
  title      TEXT NOT NULL,
  statement  TEXT NOT NULL,
  why_open   TEXT NOT NULL,
  refs       TEXT NOT NULL,                             -- JSON array of links
  area       TEXT,
  posed_by   TEXT,
  proposer   TEXT,                                      -- shown as the proposer if accepted
  email      TEXT,                                      -- private: only the owner's page shows it
  status     TEXT NOT NULL DEFAULT 'pending' CHECK (status IN ('pending', 'approved', 'rejected')),
  note       TEXT,                                      -- the owner's note, shown to the proposer on the status page
  created_at TEXT NOT NULL,
  decided_at TEXT,
  ip_hash    TEXT NOT NULL
);
CREATE INDEX IF NOT EXISTS proposal_status ON proposal (status, n);
CREATE INDEX IF NOT EXISTS proposal_ip ON proposal (ip_hash, created_at);
CREATE INDEX IF NOT EXISTS proposal_created ON proposal (created_at);
