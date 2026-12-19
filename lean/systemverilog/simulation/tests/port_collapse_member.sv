// An output port of a packed struct type connected to a vector net of the
// same width: member writes in the instance use the layout of the port's
// type (23.3.3, 7.2.1).
package p;
  typedef struct packed { logic [2:0] r; logic [3:0] d; } u_t;
  typedef struct packed { logic [1:0] a; u_t u; logic e; logic f; } s_t;
endpackage

module g import p::*; (input s_t i, output s_t o);
  always_comb begin
    o = i;
    o.u.r = 3'b010;
    o.u.d = 4'b0100;
  end
endmodule

module w (input p::s_t tl_i, output p::s_t tl_o);
  g u(.i(tl_i), .o(tl_o));
endmodule

module top;
  p::s_t x;
  wire [10:0] y;
  w dut(.tl_i(x), .tl_o(y));
  initial begin
    x = 11'b11000000011;
    #1 $display("%b %b %b", y, dut.tl_o.u, dut.tl_o.f);
  end
endmodule
