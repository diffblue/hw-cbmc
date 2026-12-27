// Undriven signals, x and z bits and uninitialised registers are
// nondeterministic with the Lean front end; the built-in front end
// gives x bits of constants the value 0.
module sub(input [3:0] a, output [3:0] b);
  assign b = a;
endmodule

module main(input clk, input [1:0] i);
  wire [3:0] u;                // not driven
  wire [3:0] y = 4'bxx01;      // x bits
  wire [3:0] z = 4'bz;         // z bits
  reg [3:0] v;                 // partly driven
  always @* v[1:0] = 2'b01;
  wire [3:0] o;
  sub s(.b(o));                // input port not connected
  reg [3:0] c;
  always @* case (i) 0: c = 1; 1: c = 'x; default: c = 2; endcase
  reg [3:0] r;                 // not initialised
  always @(posedge clk) r <= r;
  p0: assert property (y[3:2] == 0);
  p1: assert property (y[1:0] == 1);
  p2: assert property (u == 0);
  p3: assert property (z == 0);
  p4: assert property (v[3:2] == 0);
  p5: assert property (o == 0);
  p6: assert property (i != 1 || c == 0);
  p7: assert property (r == 0);
endmodule
