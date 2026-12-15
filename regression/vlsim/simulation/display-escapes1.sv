module top;
  initial begin
    $display("a\\nb\\\\c\\t\"d\"");
    $display("e\tf");
    $write("g\n");
  end
endmodule
