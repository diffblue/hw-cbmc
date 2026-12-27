module top;
  initial begin
    #4 $display("done");
    $fatal(2, "stop");
  end
endmodule
