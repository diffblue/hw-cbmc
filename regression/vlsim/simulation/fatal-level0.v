module top;
  initial begin
    #4 $display("done");
    $fatal(0, "stop at %0d", 4);
    $display("not reached");
  end
endmodule
