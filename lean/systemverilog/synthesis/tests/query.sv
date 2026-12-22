// The array query functions (20.7) for any number of packed and unpacked
// dimensions, ascending and descending: dimension 1 is the slowest varying
// one, the unpacked dimensions come before the packed ones; an integer atom
// type or a packed structure is one [n-1:0] dimension, an enum has the
// dimensions of its base type, a scalar has none; an out-of-range
// dimension gives 'x (0 here).  The values are those of Icarus Verilog and
// of the Verilator simulator, except $size(p, 5), out of range, which is 4
// with Verilator 5.054 (not 'x).
typedef struct packed { logic [2:0] a; logic b; } ps_t;
typedef enum logic [0:2] { A, B } e_t;
typedef logic [5:2][1:3] pk_t;
typedef bit [0:6][1:0][9:8] pk3_t;
module query(
  output int p_d, p_u, p_s3, p_s4, p_l4, p_s5,
  output int q_d, q_u, q_l, q_r, q_lo, q_hi, q_i, q_s,
  output int q_l2, q_r2, q_lo2, q_hi2, q_i2, q_s2,
  output int q_l4, q_r4, q_lo4, q_hi4, q_i4, q_s4,
  output int qk [0:5],
  output int s_d, s_u, s_l, s1_d, s1_l, s1_s,
  output int i_d, i_l, i_r, i_s, ps_d, ps_l, ps_s, psa_d, psa_l1, psa_l2, psa_s2,
  output int e_d, e_l, e_r, t_d, t_u, t_l3, t_i4);
  logic [3:0] p [0:1][0:2][0:4];
  pk_t q [7:0][2:-1];
  logic s;
  logic [0:0] s1;
  int i;
  ps_t ps;
  ps_t [1:0] psa;
  e_t e;
  assign p_d = $dimensions(p);
  assign p_u = $unpacked_dimensions(p);
  assign p_s3 = $size(p, 3);
  assign p_s4 = $size(p, 4);
  assign p_l4 = $left(p, 4);
  assign p_s5 = $size(p, 5);
  assign q_d = $dimensions(q);
  assign q_u = $unpacked_dimensions(q);
  assign q_l = $left(q);
  assign q_r = $right(q);
  assign q_lo = $low(q);
  assign q_hi = $high(q);
  assign q_i = $increment(q);
  assign q_s = $size(q);
  assign q_l2 = $left(q, 2);
  assign q_r2 = $right(q, 2);
  assign q_lo2 = $low(q, 2);
  assign q_hi2 = $high(q, 2);
  assign q_i2 = $increment(q, 2);
  assign q_s2 = $size(q, 2);
  assign q_l4 = $left(q, 4);
  assign q_r4 = $right(q, 4);
  assign q_lo4 = $low(q, 4);
  assign q_hi4 = $high(q, 4);
  assign q_i4 = $increment(q, 4);
  assign q_s4 = $size(q, 4);
  // the dimension is a constant after unrolling
  always_comb
    for (int k = 0; k <= 5; k++) qk[k] = $left(q, k);
  assign s_d = $dimensions(s);
  assign s_u = $unpacked_dimensions(s);
  assign s_l = $left(s);
  assign s1_d = $dimensions(s1);
  assign s1_l = $left(s1);
  assign s1_s = $size(s1);
  assign i_d = $dimensions(i);
  assign i_l = $left(i);
  assign i_r = $right(i);
  assign i_s = $size(i);
  assign ps_d = $dimensions(ps);
  assign ps_l = $left(ps);
  assign ps_s = $size(ps);
  assign psa_d = $dimensions(psa);
  assign psa_l1 = $left(psa, 1);
  assign psa_l2 = $left(psa, 2);
  assign psa_s2 = $size(psa, 2);
  assign e_d = $dimensions(e);
  assign e_l = $left(e);
  assign e_r = $right(e);
  // a data type as the argument
  assign t_d = $dimensions(pk_t);
  assign t_u = $unpacked_dimensions(pk_t);
  assign t_l3 = $left(pk3_t, 3);
  assign t_i4 = $increment(pk3_t, 1);
endmodule
