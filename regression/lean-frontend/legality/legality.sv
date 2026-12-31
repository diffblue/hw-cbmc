// Legal designs that are close to illegal ones that the type
// checker rejects (see regression/verilog-elaboration).
package P;
  parameter my_value = 123;
  int blk, gi;
endpackage

// a variable output port with an initial value (23.2.2.2)
module init_output(output logic [3:0] q = 4'd3, output reg r = 1);
endmodule

// a constant default value of an input port may refer to a parameter, and
// the port may be omitted (23.2.2.4)
module dflt #(parameter W = 4)(input a, input [7:0] b = W + 1);
endmodule

// an input port may be a variable in SystemVerilog (23.3.3)
module var_input(a);
  input a;
  reg a;
endmodule

module no_default #(parameter N, type T)(input [N-1:0] a);
  T x;
endmodule

module three(input a, b, c);
endmodule

module chain;
  import P::*;
  // the names of a wildcard import may be declared (26.3)
  for (genvar gi = 0; gi < 3; gi++) begin : blk
    wire [7:0] x;
    // a block that is elaborated later
    if (gi > 0 && gi < 2) assign x = blk[gi + 1].x;
    else assign x = 8'd1;
  end
  // two loops with the same genvar
  for (genvar i = 0; i < 2; i++) begin : a
    wire w = blk[i].x[0];
  end
  for (genvar i = 2; i < 4; i++) begin : b
    wire w = 1;
  end
  wire v = blk[2].x[0] & b[3].w;
endmodule

// the blocks of each specialization are its own
module spec #(parameter N = 1);
  for (genvar i = 0; i < N; i++) begin : g
    wire w = 1;
  end
  wire l = g[N-1].w;
endmodule

// the names of unnamed generate blocks avoid declared names (27.6)
module unnamed(input [1:0] x);
  wire genblk1 = x[0];
  parameter genblk2 = 0;
  for (genvar i = 0; i < 2; i++) begin
    wire t = x[i];
  end
  if (genblk2) wire [2:0] a;
  else wire [3:0] b = 0;
  if (1) wire c = 1;
  wire [3:0] y = genblk02.b;
  wire z = genblk01[1].t & genblk3.c & genblk1;
endmodule

module two(input a, output y);
endmodule

module main;
  unnamed u(2'b01);
  // an output that is not connected
  two i9(1'b1);
  wire [3:0] q;
  wire r;
  init_output i0(q, r);
  dflt i1(1'b0);
  var_input i2(1'b1);
  no_default #(8, int) i3(8'd1);
  no_default #(.N(4), .T(logic [1:0])) i4(4'd1);
  three i5(1'b0, , 1'b1);
  three i6();
  spec i7();
  spec #(4) i8();

  typedef struct { int a, b; } S;
  S s0 = '{b: 1, a: 2}, s1 = '{b: 1, default: 0}, s2 = '{int: 3}, s3 = '{b: 1, int: 3};
  localparam K = 1;
  int a0[2] = '{0: 1, K: 2}, a1[3] = '{K: 1, default: 0};

  typedef enum logic [1:0] { E0, E1 } e_t;
  typedef struct packed { logic a, b; } p_t;
  e_t [1:0] pe;
  p_t [3:0] ps;
  byte unsigned c;
  localparam B = $bits(ps) + $bits(s0) + $bits(P::my_value);

  int j;
  assign j = 1;
endmodule
