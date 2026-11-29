package feat;

import java.io.ByteArrayInputStream;
import java.io.StringReader;
import java.io.StringWriter;
import javax.xml.parsers.DocumentBuilder;
import javax.xml.parsers.DocumentBuilderFactory;
import javax.xml.parsers.SAXParserFactory;
import javax.xml.stream.XMLInputFactory;
import javax.xml.stream.XMLOutputFactory;
import javax.xml.stream.XMLStreamConstants;
import javax.xml.stream.XMLStreamReader;
import javax.xml.stream.XMLStreamWriter;
import javax.xml.transform.OutputKeys;
import javax.xml.transform.Transformer;
import javax.xml.transform.TransformerFactory;
import javax.xml.transform.dom.DOMSource;
import javax.xml.transform.stream.StreamResult;
import javax.xml.xpath.XPath;
import javax.xml.xpath.XPathConstants;
import javax.xml.xpath.XPathFactory;
import org.w3c.dom.Document;
import org.w3c.dom.Element;
import org.w3c.dom.NodeList;
import org.xml.sax.Attributes;
import org.xml.sax.InputSource;
import org.xml.sax.SAXParseException;
import org.xml.sax.helpers.DefaultHandler;

/** java.xml: the JDK's parsers (Xerces), its serializer and XPath, run as they are. */
public class Xml_ {
    static final String DOC =
        "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n" +
        "<!-- a library -->\n" +
        "<library xmlns:x=\"urn:example\" name=\"main\">\n" +
        "  <book id=\"b1\" year=\"1999\"><title>One &amp; Two</title><x:tag>first</x:tag></book>\n" +
        "  <book id=\"b2\" year=\"2011\"><title>Three &lt; Four</title><x:tag>second</x:tag></book>\n" +
        "  <empty/>\n" +
        "  <![CDATA[raw <text>]]>\n" +
        "</library>\n";

    static Document parse(String s, boolean ns) throws Exception {
        DocumentBuilderFactory f = DocumentBuilderFactory.newInstance();
        f.setNamespaceAware(ns);
        DocumentBuilder b = f.newDocumentBuilder();
        return b.parse(new InputSource(new StringReader(s)));
    }

    /** DOM: elements, attributes, text, namespaces. */
    public static String dom(int k) throws Exception {
        Document d = parse(DOC, true);
        Element root = d.getDocumentElement();
        NodeList books = root.getElementsByTagName("book");
        StringBuilder sb = new StringBuilder(root.getTagName() + " " + root.getAttribute("name") + " " + books.getLength());
        for (int i = 0; i < books.getLength(); i++) {
            Element b = (Element) books.item(i);
            sb.append(" [").append(b.getAttribute("id")).append(' ').append(Integer.parseInt(b.getAttribute("year")) + k).append(' ')
              .append(b.getElementsByTagName("title").item(0).getTextContent()).append(' ')
              .append(b.getElementsByTagNameNS("urn:example", "tag").item(0).getTextContent()).append(']');
        }
        return sb.append(' ').append(root.getChildNodes().getLength()).append(' ').append(root.getTextContent().trim().replace('\n', '|')).toString();
    }

    /** A document built by the program, changed, and written out. */
    public static String build(int k) throws Exception {
        Document d = DocumentBuilderFactory.newInstance().newDocumentBuilder().newDocument();
        Element root = d.createElement("numbers");
        d.appendChild(root);
        for (int i = 0; i < (k & 3) + 1; i++) {
            Element e = d.createElement("n");
            e.setAttribute("i", Integer.toString(i));
            e.setTextContent(Integer.toString(i * k) + " <&> \"q\"");
            root.appendChild(e);
        }
        root.insertBefore(d.createComment(" " + k + " "), root.getFirstChild());
        root.removeChild(root.getLastChild());
        Transformer t = TransformerFactory.newInstance().newTransformer();
        t.setOutputProperty(OutputKeys.OMIT_XML_DECLARATION, "yes");
        StringWriter w = new StringWriter();
        t.transform(new DOMSource(d), new StreamResult(w));
        return w.toString();
    }

    /** SAX: the events of a parse. */
    public static String sax(int k) throws Exception {
        StringBuilder sb = new StringBuilder();
        SAXParserFactory f = SAXParserFactory.newInstance();
        f.setNamespaceAware((k & 1) == 0);
        f.newSAXParser().parse(new ByteArrayInputStream(DOC.getBytes("UTF-8")), new DefaultHandler() {
            int depth;
            @Override public void startElement(String uri, String local, String q, Attributes a) {
                sb.append('<').append(depth++).append(q).append(uri.isEmpty() ? "" : "{" + uri + "}").append(a.getLength());
            }
            @Override public void endElement(String uri, String local, String q) { depth--; sb.append('>'); }
            @Override public void characters(char[] ch, int start, int length) { sb.append(new String(ch, start, length).trim()); }
        });
        return sb.toString();
    }

    /** A document that is not well formed: where, and why. */
    public static String malformed(int k) throws Exception {
        String[] bad = {"<a><b></a>", "<a attr=1/>", "<a>&undefined;</a>", "<a/><b/>", "", "<a><!-- -- --></a>", "<a x='1' x='2'/>", "<?xml version='1.0'?><a>\u0001</a>"};
        String s = bad[Math.floorMod(k, bad.length)];
        try {
            DocumentBuilder b = DocumentBuilderFactory.newInstance().newDocumentBuilder();
            b.setErrorHandler(null);
            b.parse(new InputSource(new StringReader(s)));
            return "parsed";
        } catch (SAXParseException e) {
            return e.getLineNumber() + ":" + e.getColumnNumber() + " " + e.getMessage();
        }
    }

    /** StAX: read by pulling, write by pushing. */
    public static String stax(int k) throws Exception {
        XMLStreamReader r = XMLInputFactory.newInstance().createXMLStreamReader(new StringReader(DOC));
        StringBuilder sb = new StringBuilder();
        while (r.hasNext()) {
            int e = r.next();
            if (e == XMLStreamConstants.START_ELEMENT) sb.append('<').append(r.getLocalName()).append(r.getAttributeCount());
            else if (e == XMLStreamConstants.END_ELEMENT) sb.append('>');
            else if (e == XMLStreamConstants.CHARACTERS && !r.isWhiteSpace()) sb.append(r.getText().trim());
            else if (e == XMLStreamConstants.COMMENT) sb.append('#').append(r.getText().trim());
            else if (e == XMLStreamConstants.CDATA) sb.append('!').append(r.getText());
        }
        StringWriter w = new StringWriter();
        XMLStreamWriter x = XMLOutputFactory.newInstance().createXMLStreamWriter(w);
        x.writeStartDocument();
        x.writeStartElement("out");
        x.writeAttribute("k", Integer.toString(k));
        x.writeCharacters("a < b & c");
        x.writeEmptyElement("e");
        x.writeEndElement();
        x.writeEndDocument();
        x.close();
        return sb + " " + w;
    }

    /** XPath over a parsed document. */
    public static String xpath(int k) throws Exception {
        Document d = parse(DOC, false);
        XPath x = XPathFactory.newInstance().newXPath();
        String[] paths = {"count(//book)", "//book[@year > 2000]/title", "sum(//book/@year)", "string(/library/@name)",
            "//book[last()]/@id", "concat(//book[1]/title, '-', name(/*))", "boolean(//empty)", "//book[title = 'One & Two']/@year"};
        String p = paths[Math.floorMod(k, paths.length)];
        NodeList all = (NodeList) x.evaluate("//book/title/text()", d, XPathConstants.NODESET);
        return p + " = " + x.evaluate(p, d) + " (" + all.getLength() + ")";
    }
}
