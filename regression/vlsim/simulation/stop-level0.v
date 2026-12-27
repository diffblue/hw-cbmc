module top;
  initial begin
    #3 $display("done");
    $stop(0);
    $display("not reached");
  end
endmodule
