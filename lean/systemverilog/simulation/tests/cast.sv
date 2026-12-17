// $cast as a function and as a task (6.24.2).
module top;
  typedef enum {red, green, blue} color_t;
  color_t c;
  int i;
  initial begin
    i = $cast(c, 1);
    $display("%0d %s", i, c.name);
    i = $cast(c, 5);
    $display("%0d %s", i, c.name);
    $cast(c, 2);
    $display("%s", c.name());
  end
endmodule
