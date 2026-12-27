// Members of structure-typed parameters in constant expressions
// (11.2.1): nested members, elements of array members, parameters built
// from assignment patterns, and parameters passed to instances (23.10).
package cfg_pkg;
  typedef struct packed {
    logic [3:0] a;
    logic [3:0] b;
  } inner_t;
  typedef struct packed {
    int unsigned XLEN;
    bit RVF;
    inner_t in;
    logic [3:0][7:0] tab;
  } cfg_t;
  localparam cfg_t Default = '{XLEN: 32, RVF: 1'b0, in: '{a: 4'd3, b: 4'd5},
                               tab: '{8'd10, 8'd20, 8'd30, 8'd40}};
  // a configuration derived from another one
  function automatic cfg_t wide(cfg_t c);
    cfg_t r = c;
    r.XLEN = 2 * c.XLEN;
    r.in.b = c.in.a + 1;
    return r;
  endfunction
  localparam cfg_t Wide = wide(Default);
  // an unpacked structure
  typedef struct { int n; int vals [3]; } ucfg_t;
  localparam ucfg_t U = '{n: 2, vals: '{7, 8, 9}};
endpackage

module core #(parameter cfg_pkg::cfg_t Cfg = cfg_pkg::Default)
    (output logic [Cfg.XLEN-1:0] pc, output logic [Cfg.in.b-1:0] q);
  `define CHECK(n, c) bit n [(c) ? 1 : -1];
  assign pc = '0;
  assign q = '0;
  logic [Cfg.tab[0]-1:0] t0;
  logic [Cfg.tab[3][3:0]-1:0] t3;
endmodule

module const_struct_param;
  import cfg_pkg::*;
  `define CHECK(n, c) bit n [(c) ? 1 : -1];
  core #(.Cfg(Wide)) u_core (.pc(), .q());
  core u_dflt (.pc(), .q());
  `CHECK(c1, $bits(u_dflt.pc) == 32 && $bits(u_dflt.q) == 5)
  `CHECK(c2, $bits(u_dflt.t0) == 40 && $bits(u_dflt.t3) == 10)
  `CHECK(c3, Wide.XLEN == 64 && Wide.in.b == 4 && Wide.in.a == 3)
  `CHECK(c4, Default.tab[1] == 8'd30 && Default.RVF == 1'b0)
  `CHECK(c5, U.n == 2 && U.vals[2] == 9 && $size(U.vals) == 3)
  localparam cfg_t P = '{default: '0, XLEN: 16};
  `CHECK(c6, P.XLEN == 16 && P.tab == '0)
  `CHECK(c7, $bits(u_core.pc) == 64 && $bits(u_core.q) == 4)
endmodule
