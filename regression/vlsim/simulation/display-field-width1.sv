module top;
  reg [11:0] r;
  initial begin
    r = 18;
    $display(":%0d: :%0h: :%5d: :%1d:", r, r, r, r);
    $display(":%0b: :%0o: :%3h: :%8b: :%4o:", r, r, r, r, r);
    $display(":%5s: :%0s: :%2s:", "abc", "abc", "abc");
    $display(":%0d: :%0h:", 0, 0);
    $write("%0d%%\n", r);
  end
endmodule
