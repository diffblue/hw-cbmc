module main;

  int a, b, c;

  // 1800-2017 11.3.6: an expression may include a blocking assignment
  // in parentheses
  initial begin
    c = 5;
    a = (b = c);
    if((a += 1)) c = (a -= 2);
  end

  final p0: assert (a == 4 && b == 5 && c == 4);

endmodule
