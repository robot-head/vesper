# Tempest replica tiers

`@vesper-test/tempest-replica-sim` runs the node code of
`packages/vesper-tempest-replica` in one process, without sockets or real
disks. Three replicas recover, persist and answer requests exactly as the
replica binary does. A `NodeLink` handler stands where the socket is, and each
replica's Chorus log and Quarry store are on Nightmare disks. The package does
what the live coordinator does (campaign, count votes, replicate, acknowledge,
propose), one message at a time, so it can deliver messages in any order.

```text
vesper build packages/vesper-tempest-replica-sim -o vesper-tempest-replica-sim
./vesper-tempest-replica-sim
```

It runs on Linux and takes a few minutes.

## Tiers

The state-space tier visits the states of the cluster breadth first with
Tempest's explorer, up to a bounded depth and number of states:

- `elections`: two campaigns and a restart, from empty replicas.
- `replication`: a second campaign, further proposals and a restart, after the
  first leader has committed an entry.

The chaos tier runs seeds of a Crucible choice tape. A seed delivers, drops and
holds back messages, isolates a replica, restarts one, and cuts the power in the
middle of a write to a replica's Raft log or Quarry WAL.

After every request both tiers read the replica's state and check:

- no term has two leaders;
- no committed entry is replaced;
- a new leader holds every committed entry;
- the Quarry rows are a prefix of the log;
- a restarted replica keeps its term, its vote and its applied rows;
- a replica ends only when a write was torn, or on an AppendEntries reply that
  finds it no longer leading that term.

Each tier also runs a planted fault, disks that come back empty after a
restart, and has to report a violation for it.

## Output

A state-space line gives the states, the transitions, the transitions that
committed an entry and the violation. A chaos line gives the seeds run, the
elections won, commits seen, restarts and replicas that ended, and the
violation. A violation on healthy disks is followed by the choices that led to
it, one to a line.

The exit status is 0 when both tiers pass and catch the planted fault, 1 or 3
when the state-space or chaos tier finds a violation, and 2 or 4 when it misses
the planted fault.
