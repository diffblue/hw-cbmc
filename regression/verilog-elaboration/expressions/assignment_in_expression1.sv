module main;

  int a, b, c;

  // 1800-2017 11.3.6: an expression may include a blocking assignment
  // in parentheses
  initial begin
    c = 5;
    a = (b = c);
  end

endmodule
