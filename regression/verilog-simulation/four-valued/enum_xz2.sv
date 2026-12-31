module main;

  typedef enum logic [1:0] {A, B, C} state_t;
  state_t s, t;

  initial begin
    // uninitialized: x, which is not the value of a name
    $display("name [%s]", s.name());
    t = s.next();
    $display("next %b", t);
    t = s.prev();
    $display("prev %b", t);
  end

endmodule
