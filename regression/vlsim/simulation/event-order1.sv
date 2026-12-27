module top;
  integer i, j;
  initial begin
    for(i = 0; i < 3; i = i + 1)
    begin
      #10;
      $display("a [%t] i = %0d", $time, i);
    end
  end
  initial begin
    for(j = 0; j < 2; j = j + 1)
    begin
      #14;
      $display("b [%t]", $time);
    end
  end
endmodule
