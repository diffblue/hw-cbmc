module top;
  string s, f = "%0d,%h";
  int q = 15;
  initial begin
    s = $sformatf("q is %0d", q);
    $display("%s", s);
    s = {s, $sformatf(" (%s)", s)};
    $display("%s", s);
    // the format string need not be a literal
    $display("%s", $sformatf(f, q, 8'(q)));
    // a string that is not a literal is not a format string
    $display($sformatf("%%0d"), " ", f);
  end
endmodule
