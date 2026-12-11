module main;

  typedef enum {A, B, C} my_enum;

  // The typedef is used first in a procedural block.
  always_comb begin
    my_enum x;
    x = B;
    assert(x == B);
  end

endmodule
