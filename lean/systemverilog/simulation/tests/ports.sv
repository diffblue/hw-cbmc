// Continuous assignments through module ports (23.3.3), a parameterized
// instance (23.10), and non-ANSI ports.
module adder #(parameter int W = 4) (input logic [W-1:0] a, b, output logic [W:0] s);
  assign s = a + b;
endmodule

module inv(x, y);
  input [7:0] x;
  output [7:0] y;
  wire [7:0] y;
  assign y = ~x;
endmodule

module tb;
  logic [3:0] a4, b4;
  logic [4:0] s4;
  logic [7:0] a8, b8;
  logic [8:0] s8;
  wire [7:0] n;
  wire [8:0] sum2 = s8 + 9'd1;   // a net declaration assignment

  adder u4 (.a(a4), .b(b4), .s(s4));
  adder #(.W(8)) u8 (a8, b8, s8);
  inv ui (.x(a8 + 8'd1), .y(n));

  initial begin
    a4 = 4'd9; b4 = 4'd8;
    a8 = 8'd200; b8 = 8'd100;
    #1 $display("s4=%0d s8=%0d n=%h sum2=%0d", s4, s8, n, sum2);
    a4 = 4'hf; b4 = 4'h1; a8 = 8'hff;
    #1 $display("s4=%0d s8=%0d n=%h sum2=%0d", s4, s8, n, sum2);
    $display("u8.W=%0d u4.W=%0d $bits(u8.s)=%0d", u8.W, u4.W, $bits(u8.s));
  end
endmodule
