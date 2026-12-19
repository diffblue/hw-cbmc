// Generate loops and conditional generate (27.4, 27.5): a ripple-carry
// adder built from full adders, and hierarchical names of generate
// blocks (27.6).
module fa (input logic a, b, ci, output logic s, co);
  assign s = a ^ b ^ ci;
  assign co = (a & b) | (ci & (a ^ b));
endmodule

module rca #(parameter N = 8) (input logic [N-1:0] a, b, output logic [N:0] s);
  logic [N:0] c;
  assign c[0] = 1'b0;
  for (genvar i = 0; i < N; i++) begin : bit_
    fa f (.a(a[i]), .b(b[i]), .ci(c[i]), .s(s[i]), .co(c[i+1]));
  end
  assign s[N] = c[N];
  if (N > 4) begin : wide
    localparam int K = N * 2;
  end else begin : narrow
    localparam int K = N;
  end
endmodule

module tb;
  logic [7:0] a, b;
  logic [8:0] s;
  logic [3:0] x, y;
  logic [4:0] z;
  rca #(8) r8 (a, b, s);
  rca #(4) r4 (x, y, z);
  initial begin
    a = 8'd100; b = 8'd57; x = 4'd7; y = 4'd9;
    #1 $display("%0d + %0d = %0d; %0d + %0d = %0d", a, b, s, x, y, z);
    a = 8'hff; b = 8'h01;
    #1 $display("%0d + %0d = %0d", a, b, s);
    $display("K: %0d %0d; carry 3 of r8: %b", r8.wide.K, r4.narrow.K, r8.bit_[3].f.co);
  end
endmodule
