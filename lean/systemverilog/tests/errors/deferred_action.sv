// 16.4: the action of a deferred assertion is a single subroutine call
module m;
  logic a, b;
  always_comb begin
    assert #0 (a == b) $display("ok"); else $error("failed");
    assert final (a == b) else begin $display("failed"); end
  end
endmodule
