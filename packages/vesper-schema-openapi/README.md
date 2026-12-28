# `@vesper-codegen/openapi`

A Loom build step that generates Vesper server types and codecs for one operation
of an OpenAPI 3.1 document. It supports the subset below and refuses everything
else. A refusal names the JSON pointer of the part it cannot generate and says
why, on the step's standard error.

## Document

- OpenAPI 3.1, as JSON of at most 65,536 bytes. OpenAPI 3.0 is refused.
- Every operation has a unique `operationId`, and no path item uses `$ref`.
- One operation is selected by a pointer such as `#/paths/~1items/post`. Without
  a pointer, the document has exactly one operation.

## Operation

- No security requirement, whether declared or inherited, and no `callbacks`.
- Parameter names contain only letters, digits and underscores. A parameter's
  schema is one of:
  - `boolean`;
  - `integer`, optionally with `format` (`int32` or `int64`), `minimum`,
    `maximum`, `exclusiveMinimum`, `exclusiveMaximum` and `multipleOf`;
  - `string`, optionally with `minLength` and `maxLength`.
- A request or response body has exactly one media type: `application/json`,
  `application/problem+json`, or `application/merge-patch+json` on a PATCH
  request. It has no `headers` or `links`.
- Response statuses are exact codes. `default` and ranges such as `2XX` are
  refused.

## Body schemas

- An object whose properties are booleans, optionally nullable.
- A `oneOf` with a discriminator, or an `allOf` of objects of boolean properties.
- For `application/json`, an array with `maxItems` of booleans, integers, or
  strings that have `maxLength`.

The keywords `description`, `title`, `example`, `examples`, `deprecated`,
`externalDocs` and `$comment` are ignored in every schema.
