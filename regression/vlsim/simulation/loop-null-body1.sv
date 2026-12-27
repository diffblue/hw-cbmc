module top;
  integer i;
  initial begin
    for(i = 0; i < 5; i++) ;
    $display("for %d", i);
    repeat(2) ;
    $display("repeat");
    while(i < 0) ;
    $display("while");
  end
endmodule
