// Severity tasks in the action blocks of immediate assertions (16.3, 20.10):
// pass and fail actions with $info, $warning, $error and $fatal, assume and
// cover, $error and $warning without arguments; $fatal ends the simulation.
module tb;
  int v = 3;
  initial begin
    assert (v == 3) $info("v is %0d", v); else $error("not printed");
    assert (v == 4) $info("not printed"); else $warning("v is %0d, not %0d", v, 4);
    assume (v > 0) else $error("not printed");
    assume (v < 0) else $info("assume failed");
    cover (v == 3) $display("covered at %0t", $time);
    cover (v == 4) $display("not printed");
    #5 assert (v != 3) else $error;
    $warning;
    $info("plain %s", "info");
    #5 assert (v != 3) else $fatal(1, "fatal: v=%0d", v);
    $display("not printed");
  end
  initial #20 $display("not printed");
endmodule
