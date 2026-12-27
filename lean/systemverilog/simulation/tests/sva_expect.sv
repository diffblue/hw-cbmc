// expect statements (16.17) and @sequence event controls (9.4.2.4)
module top;
  logic clk = 0, a = 0, b = 0, c = 0;
  bit ok;
  int n = 0;
  always #5 clk = ~clk;
  always @(posedge clk) n <= n + 1;

  sequence abc;
    @(posedge clk) a ##1 b ##1 c;
  endsequence

  initial begin
    @abc;
    $display("%0t: abc matched", $time);
  end

  initial begin
    // a ##1 b holds from the first tick after the expect: passes
    expect (@(posedge clk) a ##1 b) $display("%0t: expect 1 passed", $time);
    else $display("%0t: expect 1 failed", $time);
    // a is 0 at the next tick: fails with the else branch
    expect (@(posedge clk) a) ok = 1; else ok = 0;
    $display("%0t: expect 2 ok=%b", $time, ok);
    // without an else branch, a failure is reported
    expect (@(posedge clk) ##1 !b);
    $display("%0t: after expect 3", $time);
    #20 $finish;
  end

  initial begin
    a = 1;
    #10 b = 1;
    #10 c = 1; a = 0;
    #10 c = 0;
  end
endmodule
