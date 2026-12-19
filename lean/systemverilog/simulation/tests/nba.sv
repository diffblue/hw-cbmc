// Blocking vs. nonblocking assignments (10.4): a swap with NBAs works,
// with blocking assignments it does not; the order of the regions (4.4).
module tb;
  logic clk = 0;
  logic [7:0] a = 8'd1, b = 8'd2;   // swapped with NBAs
  logic [7:0] c = 8'd1, d = 8'd2;   // "swapped" with blocking assignments
  int x;

  always @(posedge clk) begin
    a <= b;
    b <= a;
  end

  always @(posedge clk) begin
    c = d;
    d = c;
  end

  initial begin
    x = 0;
    x <= 1;
    $display("after NBA scheduled: x=%0d", x);
    #0 $display("after #0: x=%0d", x);
    #1 $display("at time 1: x=%0d", x);
    $strobe("strobe at %0t: a=%0d b=%0d", $time, a, b);
    clk = 1;
    #1 $display("next step: a=%0d b=%0d c=%0d d=%0d", a, b, c, d);
    clk = 0;
    #1 clk = 1;
    #1 $display("second edge: a=%0d b=%0d c=%0d d=%0d", a, b, c, d);
  end
endmodule
