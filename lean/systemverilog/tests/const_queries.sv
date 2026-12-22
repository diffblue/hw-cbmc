// Constant evaluation (--show-types): array query functions for any
// number of dimensions (20.7), type keys and default applied recursively
// in assignment patterns (10.9.1, 10.9.2), unpacked arrays in the set of
// inside (11.4.13).
module const_queries;
  logic [5:2] p [7:0][0:2];
  typedef logic [3:0][1:0] pk_t;
  typedef pk_t arr_t [1:3];
  arr_t ta [5];
  typedef struct { real r; } r_t;
  localparam int D = $dimensions(p), U = $unpacked_dimensions(p);
  localparam int L2 = $left(p, 2), H3 = $high(p, 3), S1 = $size(p);
  localparam int DT = $dimensions(arr_t), S4 = $size(ta, 4), I2 = $increment(ta, 2);
  localparam integer X5 = $right(ta, 5), X0 = $left(ta, 0);
  localparam int DS = $dimensions(r_t), DR = $dimensions(real);
  localparam int A2 [2][3] = '{default: 3};
  localparam int A2E = A2[1][2];
  typedef struct { int a; byte b; } s_t;
  typedef struct { s_t in; int n; } o_t;
  localparam o_t O = '{default: 6};
  localparam int OA = O.in.a, OB = O.in.b;
  localparam s_t SA [2] = '{int: 7, default: 1};
  localparam int SAA = SA[1].a, SAB = SA[1].b;
  localparam o_t O2 = '{int: 8, default: 1};
  localparam int O2A = O2.in.a, O2B = O2.in.b, O2N = O2.n;
  typedef int ia_t [3];
  localparam ia_t PA = '{1, 3, 5};
  localparam bit I3 = 3 inside {PA}, I4 = 4 inside {PA, 7};
  localparam integer XR = $left(real);
endmodule
