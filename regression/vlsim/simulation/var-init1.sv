module top;
  logic a = 1;
  int i = 5;
  initial begin
    $display("checked");
    assert (a != 0);
    assert (i == 5);
  end
endmodule
