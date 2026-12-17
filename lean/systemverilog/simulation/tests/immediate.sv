// Immediate assertions (16.3): a passing one, a failing one with the
// default message, and one with an action block.
module tb;
  logic [3:0] v;
  initial begin
    v = 4'd5;
    assert (v == 5) $display("pass at %0t", $time);
    #10 v = 4'd6;
    assert (v == 5);
    assert (v < 4) else $error("v is %0d", v);
    v = 4'bx1x0;
    assert (v[0] == 0) else $display("unexpected");
    assert (v[1] == 1);   // x: fails (16.3)
    $display("done");
  end
endmodule
