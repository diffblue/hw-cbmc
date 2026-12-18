// `default_nettype (22.8): the net type of implicit nets (6.10) and of
// ports without a net type (23.2.2.3)
`default_nettype none
// all nets declared: ports without a net type are accepted
module explicit_nets(input logic a, input b, output y, output wire z);
  wire w;
  assign w = a & b;
  assign y = w;
  assign z = ~w;
endmodule
module explicit_nonansi(a, y);
  input a;
  output y;
  assign y = a;
endmodule
`default_nettype wand
// implicit nets of net type wand, also in a generate block
module wand_nets(input a, b, output logic o);
  assign w = a;
  assign w = b;
  and g(v, a, b);
  if (1) begin : blk
    assign u = a;
  end
  always_comb o = w | v;
endmodule
module wand_nonansi(a, y, r);
  input a;
  output y;
  output r;
  reg r;
  assign y = a;
  initial r = 0;
endmodule
`default_nettype tri1
module tri1_conn;
  wand_nets i(.a(p), .b(q), .o());
endmodule
`resetall
// `resetall: implicit nets are of type wire again
module after_resetall(input a);
  assign w = a;
endmodule
`default_nettype trireg
module t_trireg(input a); assign w = a; endmodule
`default_nettype uwire
module t_uwire(input a); assign w = a; endmodule
`default_nettype tri
module t_tri(input a); assign w = a; endmodule
`default_nettype tri0
module t_tri0(input a); assign w = a; endmodule
`default_nettype triand
module t_triand(input a); assign w = a; endmodule
`default_nettype wor
module t_wor(input a); assign w = a; endmodule
`default_nettype trior
module t_trior(input a); assign w = a; endmodule
`default_nettype wire
module t_wire(input a); assign w = a; endmodule
