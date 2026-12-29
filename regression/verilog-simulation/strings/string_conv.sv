module top;
  string s, t;
  integer i;
  real r;
  byte b = -1;
  integer u;
  initial begin
    s = "123abc"; i = s.atoi(); $display("atoi 123abc: %0d", i);
    s = "-42"; $display("atoi -42: %0d", s.atoi());
    s = "1_000x"; $display("atoi 1_000x: %0d", s.atoi());
    s = "ff_zz"; $display("atohex ff_zz: %0d", s.atohex());
    s = "777"; $display("atooct 777: %0d", s.atooct());
    s = "1011z"; $display("atobin 1011z: %0d", s.atobin());
    s = "3.25e2xyz"; r = s.atoreal(); $display("atoreal 3.25e2xyz: %0.2f", r);
    s = "abc"; $display("atoi abc: %0d", s.atoi());
    t.hextoa(255); $display("hextoa(255): %s", t);
    t.octtoa(64); $display("octtoa(64): %s", t);
    t.bintoa(10); $display("bintoa(10): %s", t);
    t.itoa(-7); $display("itoa(-7): %s", t);
    t.realtoa(2.5); $display("realtoa(2.5): %s", t);
    // the argument is converted to integer
    t.hextoa(b); $display("hextoa(b): %s", t);
    t.octtoa(b); $display("octtoa(b): %s", t);
    t.bintoa(-2); $display("bintoa(-2): %s", t);
    t.hextoa(2.5); $display("hextoa(2.5): %s", t);
    t.hextoa(255.0); $display("hextoa(255.0): %s", t);
    t.hextoa(64'h1_0000_00ff); $display("hextoa(64'h1_0000_00ff): %s", t);
    t.itoa(b); $display("itoa(b): %s", t);
    t.itoa(2.5); $display("itoa(2.5): %s", t);
    t.itoa(64'h1_0000_00ff); $display("itoa(64'h1_0000_00ff): %s", t);
    // x and z digits
    t.hextoa(u); $display("hextoa(u): %s", t);
    t.hextoa(32'bz); $display("hextoa(32'bz): %s", t);
    t.bintoa(4'b1x0z); $display("bintoa(4'b1x0z): %s", t);
    // small and large reals
    t.realtoa(1e-7); $display("realtoa(1e-7): %s %g", t, t.atoreal());
    t.realtoa(1e300); $display("realtoa(1e300): %s %g", t, t.atoreal());
    t.realtoa(3.14159265358979); $display("realtoa(3.14159265358979): %s", t);
    t.realtoa(-0.1); $display("realtoa(-0.1): %s", t);
    // signs and white space
    s = "+42"; $display("atoi +42: %0d", s.atoi());
    s = " 42"; $display("atoi  42: %0d", s.atoi());
    s = "12.9"; $display("atoi 12.9: %0d", s.atoi());
    // exponents
    s = "1e1_0"; $display("atoreal 1e1_0: %g", s.atoreal());
    s = "1e_"; $display("atoreal 1e_: %g", s.atoreal());
    s = "1e999999999"; $display("atoreal 1e999999999: %g", s.atoreal());
    s = "1e-999999999"; $display("atoreal 1e-999999999: %g", s.atoreal());
    s = "0e999999999"; $display("atoreal 0e999999999: %g", s.atoreal());
  end
endmodule
