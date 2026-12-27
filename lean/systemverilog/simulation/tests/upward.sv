// Upward and $root hierarchical references (23.6, 23.8), %m, $fatal.
module leaf;
  logic [7:0] v;
  initial begin
    #1 v = tb.x + 1;
    $display("%m: v=%0d", v);
  end
endmodule
module tb;
  logic [7:0] x = 41;
  leaf l1 ();
  initial begin
    #2 $display("%m: l1.v=%0d root=%0d", l1.v, $root.tb.l1.v);
    $fatal(1, "stop here %0d", 7);
    $display("not reached");
  end
endmodule
