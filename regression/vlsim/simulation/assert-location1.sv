module top;
  initial begin
    assert (0);


    $display("next");
    assert #0 (0);

    $display("next");
    assert final (0)
      ;

    $display("next");
  end
endmodule
