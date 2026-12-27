module top;
  reg [11:0] r;
  reg signed [7:0] s;
  reg b;
  initial begin
    r = 10;
    s = 8'hfd;
    b = 1;
    $display(":%h: :%b: :%o:", r, r, r);
    $display(":%x: :%X: :%H:", r, r, r);
    $display(":%h: :%b: :%o:", s, s, s);
    $display(":%h: :%b: :%o:", b, b, b);
  end
endmodule
