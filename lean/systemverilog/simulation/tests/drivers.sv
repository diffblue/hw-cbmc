// Legal writes of variables (6.5): procedural writes from several
// processes; different members, elements and bits by different continuous
// assignments or by continuous and procedural assignments; one continuous
// assignment per generate-loop iteration; nets with several drivers.
module drv(input logic a, output logic y);
  assign y = a;
endmodule

module top;
  struct { bit [7:0] A; bit [7:0] B; byte C; } abc;
  logic clk, sel;
  logic [7:0] m [4];
  logic [7:0] v;
  logic [3:0] g;
  logic y1, y2;
  int w;
  parameter P = 1;
  assign abc.C = sel ? 8'hBE : 8'hEF;
  always @(posedge clk) abc.B <= abc.B + 1;
  assign abc.A[3:0] = 4'h5;
  always @(posedge clk) abc.A[7:4] <= 4'h1;
  assign m[0] = 1;
  always @(posedge clk) m[1] <= 2;
  assign v[0] = 1;
  assign v[7:1] = 0;
  for (genvar i = 0; i < 4; i++) begin : gl
    assign g[i] = i[0];
  end
  if (P) begin : yes
    assign sel = 1;
  end else begin : no
    assign sel = 0;
  end
  drv d1(.a(clk), .y(y1));
  drv d2(.a(clk), .y(y2));
  initial w = 1;
  initial #1 w = 2;
  initial begin
    clk = 0;
    #1 clk = 1;
    #1 $display("%h %h %h %h %h %b %b %b%b %0d", abc.A, abc.B, abc.C, m[0], m[1], v, g, y1, y2, w);
  end
endmodule
