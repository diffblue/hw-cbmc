module top;
  string s, t;
  integer i;
  real r;
  initial begin
    s = "123abc"; i = s.atoi(); $display("%0d", i);
    s = "-42"; $display("%0d", s.atoi());
    s = "1_000x"; $display("%0d", s.atoi());
    s = "ff_zz"; $display("%0d", s.atohex());
    s = "777"; $display("%0d", s.atooct());
    s = "1011z"; $display("%0d", s.atobin());
    s = "3.25e2xyz"; r = s.atoreal(); $display("%0.2f", r);
    s = "abc"; $display("%0d", s.atoi());
    t.hextoa(255); $display("%s", t);
    t.octtoa(64); $display("%s", t);
    t.bintoa(10); $display("%s", t);
    t.itoa(-7); $display("%s", t);
    t.realtoa(2.5); $display("%s", t);
  end
endmodule
