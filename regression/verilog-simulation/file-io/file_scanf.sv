// $fscanf and $sscanf (1800-2017 21.3.4.3)
module main;
  int fd, r, a, b, c, d;
  logic [15:0] h;
  logic [3:0] x;
  real f;
  string s, t;
  byte ch;
  string text = "7 8";

  initial begin
    r = $sscanf("12 -34\n +5", "%d %d%d", a, b, c);
    $display("%0d: %0d %0d %0d", r, a, b, c);
    r = $sscanf("ff 1010 777 AB", "%h %b %o %x", a, b, c, d);
    $display("%0d: %h %h %h %h", r, a, b, c, d);
    r = $sscanf("1x0z 12zx", "%b %h", x, h);
    $display("%0d: %b %h", r, x, h);
    r = $sscanf("x", "%d", h);
    $display("%0d: %h", r, h);
    r = $sscanf("1.5 -2e3 .25", "%f", f);
    $display("%0d: %f", r, f);
    r = $sscanf("-2.5e3", "%g", f);
    $display("%0d: %f", r, f);
    r = $sscanf("  hello world", "%s%s", s, t);
    $display("%0d: '%s' '%s'", r, s, t);
    // %c does not skip white space
    r = $sscanf("a b", "%c%c", ch, h);
    $display("%0d: '%c' '%c'", r, ch, h[7:0]);
    // field widths and suppressed assignments
    r = $sscanf("12345 678", "%2d%*d %1d", a, b);
    $display("%0d: %0d %0d", r, a, b);
    // ordinary characters, %%
    r = $sscanf("k=5%,m=0x1F", "k=%d%%,m=0x%h", a, b);
    $display("%0d: %0d %0d", r, a, b);
    // a mismatch, and the end of the input before the first conversion
    a = 99;
    r = $sscanf("5 abc", "%d %d", b, a);
    $display("%0d: %0d %0d", r, b, a);
    r = $sscanf("abc", "%d", a);
    $display("%0d: %0d", r, a);
    r = $sscanf("", "%d", a);
    $display("%0d: %0d", r, a);
    // digits separated by _, wide values
    r = $sscanf("1_000", "%d", a);
    $display("%0d: %0d", r, a);
    // the format and the input are variables; %m reads nothing
    s = "%d %d %m";
    r = $sscanf(text, s, a, b, t);
    $display("%0d: %0d %0d %s", r, a, b, t);

    fd = $fopen("data_file_scanf.out", "w+");
    $fdisplay(fd, "add 1 2\nsub 5 3\n\nmul 4 x");
    r = $rewind(fd);
    forever begin
      a = -1; b = -1;
      r = $fscanf(fd, "%s %d %d\n", s, a, b);
      $display("%0d: %s %0d %0d", r, s, a, b);
      if(r != 3) break;
    end
    r = $fscanf(fd, "%d", a);
    $display("at end: %0d %0d", r, $feof(fd) != 0);
    $fclose(fd);
  end
endmodule
