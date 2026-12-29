module top;
  string s = "abc", t = "abd", c;
  int n = 2;
  initial begin
    $display("%0d %0d %0d", s == "abc", s != t, s == t);
    $display("%0d %0d %0d %0d", s < t, s <= t, s > t, s >= "abc");
    if(s == "abc") $display("equal");
    if("abcd" > s) $display("prefix is less");
    c = s < t ? "less" : "greater or equal";
    $display("%s", c);
    $display("%s|%s|", {n{s}}, {0{s}});
    $display("%0d %0d %0d", s[0], s[3], s[-1]);
    s[1] = "x";
    s[2] = 0;
    s[9] = "y";
    $display("%s", s);
  end
endmodule
