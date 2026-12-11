class Base;
endclass

class Derived extends Base;
endclass

module main;
  Base b;
  Derived d;

  // a base class handle cannot be assigned to a derived class variable
  initial d = b;
endmodule
