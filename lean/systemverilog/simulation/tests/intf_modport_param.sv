// Parameters and types of an interface are visible through a modport
// (25.5), also of a specialization; a non-ANSI interface port with a
// modport (A.2.1.2).
interface mp_if #(parameter int W = 3);
  typedef logic [W-1:0] t;
  t a;
  modport m (input a);
endinterface

module mp_sub (p, o);
  mp_if.m p;
  output int o;
  localparam int Q = p.W;
  typedef p.t vt;
  vt v;
  assign v = p.a;
  assign o = Q * 100 + $bits(v) * 10 + v;
endmodule

module top;
  mp_if #(5) i();
  int o;
  mp_sub u(.p(i), .o(o));
  initial begin
    i.a = 5'd7;
    #1 $display("%0d", o);
  end
endmodule
