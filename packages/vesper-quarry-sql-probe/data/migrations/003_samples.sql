CREATE TABLE pending(id U64);
DROP TABLE pending;
CREATE TABLE samples (
    id U64 NOT NULL,
    total_cents BIGINT,
    rating DOUBLE NOT NULL,
    visible BOOLEAN NOT NULL,
    name TEXT,
    payload BLOB NOT NULL
);
