module top;
  initial begin
    #5 $display("done");
    $finish(2);
    $display("not reached");
  end
endmodule
