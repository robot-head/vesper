SELECT a.id IS NULL AS right_only, a.id AS first_id, c.id AS second_id,
       a.total_cents, a.visible AND NOT b.visible AS priority,
       b.total_cents = c.total_cents AS same
  FROM samples a LEFT JOIN samples b
    ON a.total_cents = b.total_cents AND a.id <> b.id
  FULL OUTER JOIN samples c
    ON (a.id = c.id OR b.id = c.id) AND c.visible
 WHERE a.id IS NULL OR b.id IS NULL OR c.id IS NULL
    OR (a.visible <> b.visible AND NOT (c.total_cents < :threshold))
