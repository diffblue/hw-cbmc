// Nested classes (8.23): scoping, class scope references `A::B`, `A::B::t`,
// access to the static and local members of the containing class,
// nested classes of specializations (8.25).
package pk;
  class POuter #(int W = 8);
    typedef bit [W-1:0] word_t;
    class Item;
      rand word_t data;
      rand int unsigned len;
      constraint c { len < W; data != 0; }
    endclass
    Item items[$];
    function void add();
      Item it = new;
      void'(it.randomize() with { len == 2; });
      items.push_back(it);
    endfunction
  endclass
endpackage

class Outer;
  typedef int count_t;
  localparam int N = 4;
  int outerProp;
  local int outerLocalProp;
  static int outerStaticProp;
  static local int outerLocalStaticProp;
  class Node;
    int value;
    Node next;
    count_t c;
    function new(int v); value = v + N + outerLocalStaticProp; endfunction
    function Node link(Node n); next = n; return this; endfunction
    function void innerMethod(Outer h);
      outerStaticProp = 0;
      outerLocalStaticProp = 0;
      h.outerProp = 0;
      h.outerLocalProp = 0;
      Outer::outerStaticProp = 1;
    endfunction
    class Leaf;
      typedef Node node_t;
      node_t up;
    endclass
  endclass
  Node head;
  class Stack #(type T = int);
    T items[$];
    function void push(T x); items.push_back(x); endfunction
  endclass
  Stack #(Node) st;
  function void add(int v);
    Node n = new(v);
    head = n.link(head);
    st = new;
    st.push(n);
  endfunction
  static function Node make(int v);
    Outer::Node n = new(v);
    return n;
  endfunction
endclass

class StringList;
  class Node;
    string name;
    Node link;
  endclass
endclass

// a forward declaration of a nested class (6.18)
class Fwd;
  typedef class Item;
  Item head;
  class Item;
    int v;
    Item next;
  endclass
  function void push(int v);
    Item it = new;
    it.v = v;
    it.next = head;
    head = it;
  endfunction
endclass

class Derived extends Outer;
  Node extra;
  Outer::Node::Leaf leaf;
endclass

module top;
  import pk::*;
  pk::POuter #(16) o16;
  Outer o;
  Outer::Node n;
  Outer::Node::Leaf::node_t n2;
  StringList::Node s;
  Outer::Stack #(int) st;
  pk::POuter#(16)::Item it16;
  initial begin
    o = new;
    o.add(1);
    n = Outer::make(2);
    n = new(5);
    n2 = n;
    s = new;
    s.name = "a";
    st = new;
    st.push(3);
    it16 = new;
    it16.data = 16'hffff;
    $display("%0d", n.value);
  end
endmodule
