CREATE TABLE orders (
    order_id U64 NOT NULL,
    org_id U64 NOT NULL,
    total_cents I64 NOT NULL,
    created_epoch_s U64 NOT NULL,
    customer_ref TEXT NOT NULL
);
