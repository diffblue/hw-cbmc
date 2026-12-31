package p1;
  class C;
    int x;
  endclass
endpackage

package p2;
  class C;
    int y;
  endclass
endpackage

module class_scope;
  p1::C a;
  p2::C b;

  initial begin
    a = new;
    b = new;
    a.x = 1;
    b.y = 2;
  end
endmodule
