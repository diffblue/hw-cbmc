module top;
  initial begin
    #5 $display("done");
    $finish(0);
    $display("not reached");
  end
endmodule
