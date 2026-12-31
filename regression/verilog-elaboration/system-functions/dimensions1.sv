// $dimensions, $unpacked_dimensions and the dimension argument of the
// array query functions, 1800-2017 20.7
module main;

  typedef enum logic [0:2] { A, B } ascending_enum_t;
  typedef enum { C, D } int_enum_t;
  typedef struct packed { logic [2:0] a; logic b; } struct_t;

  logic scalar;
  logic [0:0] vector1;
  int integer_atom;
  ascending_enum_t ascending_enum;
  int_enum_t int_enum;
  struct_t packed_struct;
  ascending_enum_t [3:1] enum_array;
  logic unpacked_scalars [0:3];
  logic [5:2][1:3] mixed [7:0][2:-1];

  // a scalar has no dimensions
  scalar1: assert final ($dimensions(scalar) == 0);
  scalar2: assert final ($unpacked_dimensions(scalar) == 0);
  scalar3: assert final ($left(scalar) === 'x);
  vector: assert final ($dimensions(vector1) == 1);
  atom1: assert final ($dimensions(integer_atom) == 1);
  atom2: assert final ($left(integer_atom) == 31);

  // an enum has the dimensions of its base type
  enum1: assert final ($dimensions(ascending_enum) == 1);
  enum2: assert final ($left(ascending_enum) == 0);
  enum3: assert final ($right(ascending_enum) == 2);
  enum4: assert final ($increment(ascending_enum) == -1);
  enum5: assert final ($left(int_enum) == 31);
  enum6: assert final ($dimensions(enum_array) == 2);
  enum7: assert final ($left(enum_array, 2) == 0);

  struct1: assert final ($dimensions(packed_struct) == 1);
  struct2: assert final ($left(packed_struct) == 3);

  // unpacked dimensions first, then packed ones
  unpacked1: assert final ($dimensions(unpacked_scalars) == 1);
  unpacked2: assert final ($unpacked_dimensions(unpacked_scalars) == 1);
  mixed1: assert final ($dimensions(mixed) == 4);
  mixed2: assert final ($unpacked_dimensions(mixed) == 2);
  mixed3: assert final ($left(mixed) == 7 && $left(mixed, 1) == 7);
  mixed4: assert final ($right(mixed, 2) == -1 && $size(mixed, 2) == 4);
  mixed5: assert final ($low(mixed, 3) == 2 && $high(mixed, 3) == 5);
  mixed6: assert final ($increment(mixed, 4) == -1);

  // dimensions that do not exist
  mixed7: assert final ($left(mixed, 0) === 'x);
  mixed8: assert final ($left(mixed, 5) === 'x);

endmodule
