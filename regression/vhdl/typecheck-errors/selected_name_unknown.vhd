-- IEEE 1076-2008 8.3: the suffix of a selected name whose prefix
-- denotes a package shall be a declaration of the package.
package pk is
  constant k : integer := 1;
end;
entity selected_name_unknown is
  port(o : out integer);
end;
architecture rtl of selected_name_unknown is
begin
  o <= work.pk.x; -- illegal: pk has no x
end;
