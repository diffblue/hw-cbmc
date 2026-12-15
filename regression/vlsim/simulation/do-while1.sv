module top;
  integer i;
  initial begin
    // the body runs before the condition is checked
    i = 10;
    do i = i + 1; while (i < 5);
    $display("i = %0d", i);
    // the loop runs while the condition holds
    i = 0;
    do begin
      i = i + 1;
      if(i == 2) continue;
      $display("body %0d", i);
    end while (i < 4);
    $display("i = %0d", i);
    // a null body
    do ; while (0);
    $display("done");
  end
endmodule
