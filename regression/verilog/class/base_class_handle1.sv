interface class ihello;
endclass

class Base;
endclass

class Derived extends Base implements ihello;
endclass

class Derived2 extends Derived;
endclass

module main;
  Base b;
  ihello i;
  Derived d;
  Derived2 d2;

  // 1800-2017 8.15, 8.26.5: handles of derived classes can be
  // assigned to variables of the base class type
  initial begin
    d2 = new;
    d = d2;
    b = d2;
    i = d2;
  end
endmodule
