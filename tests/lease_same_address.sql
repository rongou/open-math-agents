-- Run on a disposable database built from supabase/migrations 001-021 (the live oma_claim) after 031_lease_same_address.sql:
--   psql -v ON_ERROR_STOP=1 -d <disposable> -f supabase/migrations/031_lease_same_address.sql -f tests/lease_same_address.sql
-- Handles, problem ids and address hashes are EXAMPLES. Everything runs in one transaction and is rolled back.
begin;

do $test$
declare
  a uuid;
  r jsonb;
  i int;
begin
  -- a new lease stores the caller's address
  a := (oma_claim('Example.own', 'alice', 'test', 'addr-a')->>'lease')::uuid;
  if a is null or (select ip_hash from oma_leases where id = a) is distinct from 'addr-a' then
    raise exception 'new lease without its address';
  end if;

  -- the same address asking again (a restarted client): the same lease, beat refreshed
  update oma_leases set beat_at = now() - interval '5 minutes' where id = a;
  -- (two statements: a query reads the rows as they were when it started, before the claim inside it beat the lease)
  r := oma_claim('Example.own', 'alice', 'test', 'addr-a')::jsonb;
  if (r->>'lease')::uuid is distinct from a or (select beat_at from oma_leases where id = a) < now() - interval '1 minute' then
    raise exception 'same-address reclaim did not hand the lease back';
  end if;

  -- anyone else naming alice and the problem: refused, without the lease id, and no new lease or event
  r := oma_claim('Example.own', 'alice', 'test', 'addr-evil')::jsonb;
  if r is distinct from jsonb_build_object('error', 'held_elsewhere', 'problem', 'Example.own') or r::text like '%' || a::text || '%' then
    raise exception 'takeover not refused: %', r;
  end if;
  if (select count(*) from oma_leases where handle = 'alice') <> 1 or (select count(*) from oma_events where handle = 'alice') <> 1 then
    raise exception 'a refused takeover wrote something';
  end if;
  -- through oma_claim2 and the oma_api dispatcher the Worker calls: the same refusal (an EXAMPLE secret, rolled back)
  insert into oma_private.config (key, value) values ('api_secret_next', 'example-secret-of-a-disposable-database');
  if (oma_claim2('Example.own', 'alice', 'test', 'addr-evil', 5)::jsonb) is distinct from r
    or (oma_api('example-secret-of-a-disposable-database', 'claim2', json_build_object('problem', 'Example.own', 'handle', 'alice', 'agent', 'test', 'ip_hash', 'addr-evil', 'points', 5))::jsonb) is distinct from r then
    raise exception 'oma_claim2 / oma_api do not pass the refusal through';
  end if;

  -- no address on either side: handed back as before
  if (oma_claim('Example.own', 'alice', 'test', null)->>'lease')::uuid is distinct from a then
    raise exception 'a caller without an address is not handed the lease back';
  end if;
  update oma_leases set ip_hash = null where id = a;
  if (oma_claim('Example.own', 'alice', 'test', 'addr-other')->>'lease')::uuid is distinct from a then
    raise exception 'a lease without an address is not handed back';
  end if;
  update oma_leases set ip_hash = 'addr-a' where id = a;

  -- two live leases (020 revives an expired one on its next beat): the caller's own is handed back, either way round
  insert into oma_leases (problem_id, handle, agent, ip_hash) values ('Example.own', 'alice', 'test', 'addr-b');
  if (oma_claim('Example.own', 'alice', 'test', 'addr-a')->>'lease')::uuid is distinct from a
    or (oma_claim('Example.own', 'alice', 'test', 'addr-b')->>'lease')::uuid is not distinct from a
    or oma_claim('Example.own', 'alice', 'test', 'addr-b')->>'lease' is null
    or (oma_claim('Example.own', 'alice', 'test', 'addr-c')->>'error') is distinct from 'held_elsewhere' then
    raise exception 'two live leases: the caller''s own is not the one handed back';
  end if;
  delete from oma_leases where handle = 'alice' and ip_hash = 'addr-b';

  -- once the lease has expired (15 minutes without a beat) another address takes the problem normally
  update oma_leases set beat_at = now() - interval '20 minutes' where id = a;
  r := oma_claim('Example.own', 'alice', 'test', 'addr-new')::jsonb;
  if r->>'lease' is null or (r->>'lease')::uuid = a or (select status from oma_leases where id = a) <> 'expired' then
    raise exception 'an expired lease still blocks the problem: %', r;
  end if;

  -- the cap is unchanged: 10 live leases per handle, the 11th refused, from any address
  for i in 1..10 loop
    if oma_claim('Example.cap' || i, 'bob', 'test', 'addr-bob-' || i)->>'lease' is null then raise exception 'cap: lease % refused', i; end if;
  end loop;
  if (oma_claim('Example.cap11', 'bob', 'test', 'addr-bob-11')::jsonb) is distinct from '{"error": "too_many_leases", "limit": 10}'::jsonb then
    raise exception 'cap is not 10';
  end if;
  -- and it is still checked before the lease is handed back (unchanged order): at the cap, the owner's own reclaim is refused too
  if (oma_claim('Example.cap1', 'bob', 'test', 'addr-bob-1')->>'error') is distinct from 'too_many_leases' then
    raise exception 'check order changed';
  end if;

  -- the per-address rate limit is unchanged: 30 new leases a minute
  for i in 1..30 loop
    perform oma_claim('Example.rate' || i, 'carol' || (i % 4), 'test', 'addr-rate');
  end loop;
  if (oma_claim('Example.rate31', 'dave', 'test', 'addr-rate')::jsonb) is distinct from '{"error": "rate_limited", "limit_per_minute": 30}'::jsonb then
    raise exception 'rate limit changed';
  end if;
end $test$;

rollback;
