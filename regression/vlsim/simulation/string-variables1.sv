module top;
  typedef string str_t;
  string empty, s = "initial";
  str_t t;
  integer i = 66;
  initial begin
    $display("[%s]", empty);
    $display("[%s]", s);
    s = "assigned";
    t = s;
    s = {t, "-", s};
    $display(s);
    $display("[%12s]", t);
    s = {"a string literal with more than sixteen characters", {3{"0123"}}};
    $display("%s", s);
    s = "";
    for(int j = 0; j < 3; j++)
      s = {s, "*"};
    $display("%s", s);
    s = "n1";
    s <= "n2";
    $display("%s", s);
    #1 $display("%s", s);
    s = string'(i);
    $display("cast %s %0d", s, int'(s));
    begin
      string s;
      s = "local";
      $display("%s", s);
    end
    $display("%s", s);
  end
endmodule
